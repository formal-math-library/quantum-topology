/-
Framed tangles given by parametrised curves, and isotopies along straight lines.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Completion
import Canon.Lemmas.FieldTheoryResults.FramedCurves.SpinLift
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Interpolation
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Transport

/-!
# Parametrised framed tangles

A framed tangle is given by parametrised arcs and circles with bases of their normal spaces.  Its
curves are directed so that the velocities complete these bases to positive ones.  The completed
bases turn along each curve by an element of the spin group.  Along straight lines to curves in
general position the tangle is isotopic to one with the same turnings.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsFramedSystem e A V`: such curves `A` with bases `V`.

## Main results

* `FieldTheoryResults.FramedCurves.IsFramedSystem.exists_of_isSkew`
-/

open Set Filter Topology Function Matrix InnerProductSpace
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ}

namespace IsFramedMotion

variable {ι : Type*} {p : ι → ℝ} {X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V : ι → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (h : IsFramedMotion p X V)
include h

/-- Moving framed curves keep their direction. -/
theorem inner_cross_pos {i : ι} {s t : ℝ} (h₀ : 0 < ⟪cross (V i (s, t)), velocity X i (s, t)⟫)
    (s' : ℝ) : 0 < ⟪cross (V i (s', t)), velocity X i (s', t)⟫ := by
  have hc : Continuous fun s => ⟪cross (V i (s, t)), velocity X i (s, t)⟫ :=
    (continuous_cross.comp ((h.continuous_frame i).comp (by fun_prop))).inner
      ((continuous_velocity (h.contDiff i)).comp (by fun_prop))
  by_contra hle
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ s') (mem_univ s)
    hc.continuousOn continuous_const.continuousOn (not_lt.1 hle) h₀.le
  exact inner_cross_ne_zero (h.linearIndependent_frame i _) (h.deriv_ne i u t)
    (h.inner_frame i u t) hu

theorem continuous_completion (i : ι) : Continuous fun x => completion (V i x) :=
  continuousOn_completion.comp_continuous (h.continuous_frame i) (h.linearIndependent_frame i)

end IsFramedMotion

variable {a b : List Bool} {α β : Type*} {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}

/-- Moving framed tangles keep their turnings. -/
theorem IsFramedMotion.hasTurning {X : α ⊕ β → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {V : α ⊕ β → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (h : IsFramedMotion period X V) (hV : ∀ s, HasEndFrames e fun i t => V i (s, t)) {i : α ⊕ β}
    {r : spin (EuclideanSpace ℝ (Fin (k + 2)))} {s : ℝ}
    (hr : HasTurning (fun t => completion (V i (s, t))) r) (s' : ℝ) :
    HasTurning (fun t => completion (V i (s', t))) r := by
  refine HasTurning.of_homotopy_of_ends (h.continuous_completion i)
    (fun x => completion_mem (h.linearIndependent_frame i x)) ?_ hr s'
  rcases i with i | j
  · have h2 : ∀ s ε, V (.inl i) (s, beyond ε 0) = endFrame (e (i, ε)) := fun s ε =>
      hV s i ε 0 le_rfl
    have h3 : ∀ s, V (.inl i) (s, 1) = endFrame (e (i, true)) := fun s => by
      simpa [beyond] using h2 s true
    have h4 : ∀ s, V (.inl i) (s, 0) = endFrame (e (i, false)) := fun s => by
      simpa [beyond] using h2 s false
    exact .inl fun s => ⟨by rw [h3, h3], by rw [h4, h4]⟩
  · refine .inr fun s => ?_
    have h2 : V (.inr j) (s, 1) = V (.inr j) (s, 0) := by
      simpa using h.frame_periodic (.inr j) s 0
    rw [h2]

/-- The arcs and circles `A` with the bases `V` are a framed tangle, directed so that the velocities
complete the bases to positive ones. -/
structure IsFramedSystem (e : α × Bool ≃ Fin a.length ⊕ Fin b.length)
    (A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (V : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  motion : IsFramedMotion period (fun i x => A i x.2) fun i x => V i x.2
  exists_hasEnds : ∃ P, HasEnds e P A
  hasEndFrames : HasEndFrames e V
  inner_cross_pos i t : 0 < ⟪cross (V i t), deriv (A i) t⟫

namespace IsFramedSystem

variable {A G : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The framed tangle of parametrised framed curves. -/
theorem exists_isTracedBy [Finite α] [Finite β] (h : IsFramedSystem e A V) :
    ∃ M : FramedCurves k a b, IsTracedBy M A V := by
  obtain ⟨P, hP⟩ := h.exists_hasEnds
  exact ⟨toFramedCurves (s := 0) h.motion hP h.hasEndFrames,
    fun x => Iff.rfl, fun i t _ => h.motion.frameAt_apply i 0 t⟩

/-- The arcs and circles may be numbered otherwise. -/
theorem reindex {α' β' : Type*} (h : IsFramedSystem e A V) (σ : α' ≃ α) (τ : β' ≃ β)
    {e' : α' × Bool ≃ Fin a.length ⊕ Fin b.length} (he : ∀ i ε, e (σ i, ε) = e' (i, ε)) :
    IsFramedSystem e' (fun i => A (Sum.map σ τ i)) fun i => V (Sum.map σ τ i) := by
  have hp : ∀ i, period (Sum.map σ τ i) = period i := by rintro (i | j) <;> rfl
  have hi : Injective (Sum.map σ τ) := σ.injective.sumMap τ.injective
  have hm := h.motion
  obtain ⟨P, hP⟩ := h.exists_hasEnds
  refine ⟨⟨⟨fun i => hm.contDiff _, fun i s t => hp i ▸ hm.periodic _ s t, fun i => hm.deriv_ne _,
    fun i j s t t' hij => ?_, fun R => ?_⟩, fun i => hm.continuous_frame _,
    fun i s t => hp i ▸ hm.frame_periodic _ s t, fun i => hm.linearIndependent_frame _,
    fun i => hm.inner_frame _⟩, ⟨P, ?_⟩, fun i ε u hu => ?_, fun i => h.inner_cross_pos _⟩
  · obtain ⟨h1, h2⟩ := hm.eq_of_eq _ _ s t t' hij
    exact ⟨hi h1, hp i ▸ h2⟩
  · obtain ⟨r, hr⟩ := hm.proper R
    exact ⟨r, fun i s t hs ht => hp i ▸ hr _ s t hs ht⟩
  · exact { hP with
      beyond_eq := fun i ε => he i ε ▸ hP.beyond_eq (σ i) ε
      arc_inside := fun i => hP.arc_inside (σ i)
      circle_inside := fun j => hP.circle_inside (τ j)
      mem_Ioo := fun i => hP.mem_Ioo _ }
  · rw [← he]
    exact h.hasEndFrames (σ i) ε u hu

/-- **Isotopies along straight lines.**  A framed tangle is isotopic to one on given curves in
general position, with the same turnings. -/
theorem exists_of_isSkew [Finite α] [Finite β] (h : IsFramedSystem e A V)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGp : ∀ i, Periodic (G i) (period i))
    {Q : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))} (hQ : HasEnds e Q G)
    (hs : IsSkew A G) :
    ∃ W, IsFramedSystem e G W ∧
      (∀ i r, HasTurning (fun t => completion (V i t)) r →
        HasTurning (fun t => completion (W i t)) r) ∧
      ∀ {M N : FramedCurves k a b}, IsTracedBy M A V → IsTracedBy N G W → M.IsIsotopic N := by
  obtain ⟨P, hP⟩ := h.exists_hasEnds
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i =>
    (h.motion.contDiff i).comp (contDiff_prodMk_right 0)
  have hX := isMovingSystem_lineMotion h.motion.toIsMovingSystem hG hGp hP hQ hs
  have hX0 : ∀ i t, lineMotion A G i (0, t) = A i t := fun i t => by simp [lineMotion]
  have hX1 : ∀ i t, lineMotion A G i (1, t) = G i t := fun i t => by simp [lineMotion]
  have hv : ∀ i s t, velocity (lineMotion A G) i (s, t) = deriv (A i) t +
      Real.smoothTransition s • (deriv (G i) t - deriv (A i) t) := fun i s t =>
    deriv_lineMotion ((hA i).differentiable (by simp)) ((hG i).differentiable (by simp)) s t
  have hv0 : ∀ i t, velocity (lineMotion A G) i (0, t) = deriv (A i) t := fun i t => by
    rw [hv, Real.smoothTransition.zero, zero_smul, add_zero]
  -- outside the cube the velocities keep their direction
  have hout : ∀ i ε s u, 0 ≤ u → ∃ c : ℝ, 0 < c ∧
      velocity (lineMotion A G) (.inl i) (s, beyond ε u) =
        c • velocity (lineMotion A G) (.inl i) (0, beyond ε u) := fun i ε s u hu => by
    obtain ⟨c, hc, h1⟩ := hP.exists_deriv_beyond (i := i) ((hA _).differentiable (by simp)) ε
    obtain ⟨d, hd, h2⟩ := hQ.exists_deriv_beyond (i := i) ((hG _).differentiable (by simp)) ε
    have h3 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 hc) (mem_Ioi.2 hd)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    refine ⟨_, div_pos h3 hc, ?_⟩
    generalize (bif ε then (1 : ℝ) else -1) • outward (e (i, ε)) = v at h1 h2
    rw [hv0, hv, h1 u hu, h2 u hu, smul_smul _ c, div_mul_cancel₀ _ hc.ne', ← sub_smul, smul_smul,
      ← add_smul]
    rfl
  obtain ⟨W, hW, hW0, hWV⟩ := exists_isFramedMotion hX (V := V) (by simpa only [hX0] using h.motion)
    fun i s t r hr h0 => by
      by_cases ht : i.isLeft → t ∈ Ioo (0 : ℝ) 1
      · rw [hv0, hv] at h0
        by_cases hτ : Real.smoothTransition s = 0
        · rw [hτ, zero_smul, add_zero, eq_comm, ← sub_eq_zero, ← one_smul ℝ (deriv (A i) t),
            smul_smul, ← sub_smul, smul_eq_zero] at h0
          exact h0.elim (fun h0 => by linarith) (h.motion.deriv_ne i 0 t)
        · refine hs.deriv_ne i ht ((r - 1 + Real.smoothTransition s) / Real.smoothTransition s) ?_
          refine smul_right_injective _ hτ ?_
          show Real.smoothTransition s • _ = Real.smoothTransition s • _
          rw [smul_smul, mul_div_cancel₀ _ hτ]
          linear_combination (norm := module) h0
      · push Not at ht
        obtain ⟨hi, ht⟩ := ht
        obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hi
        obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq ht
        obtain ⟨c, hc, h1⟩ := hout i ε s u hu
        rw [h1, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h0
        exact h0.elim (fun h0 => by linarith) (hX.deriv_ne _ 0 _)
  have hV' : ∀ s, HasEndFrames e fun i t => W i (s, t) := fun s i ε u hu =>
    (hWV _ s _ (hout i ε s u hu)).trans (h.hasEndFrames i ε u hu)
  have hE := fun s => hP.interpolate hQ
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun i t => W i (1, t), ⟨by simpa only [hX1] using hW.freeze 1, ⟨Q, hQ⟩, hV' 1,
    fun i t => ?_⟩, fun i r hr => ?_, fun {M N} hM hN => ?_⟩
  · have h1 := hW.inner_cross_pos (i := i) (s := 0) (t := t) (by
      rw [hW0, hv0]
      exact h.inner_cross_pos i t) 1
    rwa [hv, Real.smoothTransition.one, one_smul, add_sub_cancel] at h1
  · exact hW.hasTurning hV' (s := 0) (by simpa only [hW0] using hr) 1
  · exact isIsotopic_of_isFramedMotion hW hE hV' (by simpa only [hX0, hW0] using hM)
      (by simpa only [hX1] using hN)

end IsFramedSystem

end FieldTheoryResults.FramedCurves
