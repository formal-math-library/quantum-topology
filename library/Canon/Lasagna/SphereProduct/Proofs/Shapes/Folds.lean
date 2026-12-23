/-
A pair of parallels capped off and born anew, beside parallels that move.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictures
import Canon.Lemmas.StatementNotions.CapCup

/-!
# Folds

Parallels move along a motion with a moving arc.  An annulus over the arc caps the two parallels at
its ends off, and another one bears them anew; the points of both move along with the arc.  This
picture has a diagram whose map does not change with the schedule of the motion.

## Main definitions and results

* `Lasagna.Shape.foldCurve`: the curves of the picture along a schedule.
* `Lasagna.Shape.exists_foldDiagram`: its diagram.
* `Lasagna.Theory.totalMap_eq_of_foldSchedules`: schedules with equal ends give equal maps.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open StatementNotions (cappedRadius)

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m}
  {Γ : ℝ → ℝ → ℂ} {x y : ℝ} {φ ψ : ℝ → ℝ}

namespace Shape

/-- The radii of the annulus that caps a pair off, for `false`, and of the one that bears it
anew. -/
def foldRadius (b : Bool) : ℝ → ℝ := if b then bornRadius else cappedRadius

/-- The parameter of the arc along an annulus: it stands still near the ends, and the annulus that
bears the pair anew is run backwards. -/
def foldTime (b : Bool) (u : ℝ) : ℝ :=
  Real.smoothTransition (if b then 2 - 3 * u else 3 * u - 1)

/-- The radius along a curve of the picture. -/
def foldLevel (dir : σ → ℝ) : σ ⊕ Bool → ℝ → ℝ :=
  Sum.elim (fun a => motionRadius (1 / 2) (dir a)) foldRadius

/-- The place along a curve of the picture at a time of the motion. -/
def foldPlace (W : σ → ℝ → ℂ) (Γ : ℝ → ℝ → ℂ) : σ ⊕ Bool → ℝ → ℝ → ℂ :=
  Sum.elim (fun a s _ => W a s) fun b s u => Γ s (foldTime b u)

/-- **The curves of a fold**: the parallels, the annulus that caps the pair off and the one that
bears it anew. -/
def foldCurve (W : σ → ℝ → ℂ) (dir : σ → ℝ) (Γ : ℝ → ℝ → ℂ) (φ : ℝ → ℝ) (α : σ ⊕ Bool) (u : ℝ) :
    ℝ × ℂ :=
  (foldLevel dir α u, foldPlace W Γ α (φ (foldLevel dir α u)) u)

theorem foldRadius_eq (b : Bool) (u : ℝ) : foldRadius b u =
    (if b then 1 else 1 / 2) + (if b then -(1 / 4) else 1 / 8) * Real.sin (Real.pi * u) := by
  cases b <;> simp [foldRadius, cappedRadius, bornRadius] <;> ring

theorem hasDerivAt_foldRadius (b : Bool) (u : ℝ) : HasDerivAt (foldRadius b)
    ((if b then -(1 / 4) else 1 / 8) * (Real.pi * Real.cos (Real.pi * u))) u := by
  obtain ⟨h₁, h₂⟩ := StatementNotions.hasDerivAt_radius u
  cases b
  · exact h₁.congr_deriv (by simp; ring)
  · exact h₂.congr_deriv (by simp; ring)

/-- The sine along a half turn is at least the distance from the ends. -/
theorem two_mul_le_sin {η u : ℝ} (hη : 0 ≤ η) (hu : u ∈ Icc η (1 - η)) :
    2 * η ≤ Real.sin (Real.pi * u) := by
  have key : ∀ v ∈ Icc η (1 / 2), 2 * η ≤ Real.sin (Real.pi * v) := fun v hv => by
    have h := Real.mul_le_sin (x := Real.pi * v) (mul_nonneg Real.pi_pos.le (hη.trans hv.1))
      (by nlinarith [Real.pi_pos, hv.2])
    have e : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp
    linarith [hv.1]
  rcases le_total u (1 / 2) with h | h
  · exact key u ⟨hu.1, h⟩
  · have := key (1 - u) ⟨by linarith [hu.2], by linarith⟩
    rwa [mul_sub, mul_one, Real.sin_pi_sub] at this

/-- Sines along a half turn agree at symmetric parameters only. -/
theorem eq_or_eq_of_sin_eq {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : Real.sin (Real.pi * u) = Real.sin (Real.pi * v)) : u = v ∨ u = 1 - v :=
  eq_or_eq_one_sub_of_bornHeight_eq (by
    rw [bornHeight_eq hu, bornHeight_eq hv, bornRadius, bornRadius, h])

theorem foldTime_mem (b : Bool) (u : ℝ) : foldTime b u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem foldTime_one_sub (b : Bool) (u : ℝ) : foldTime b (1 - u) = 1 - foldTime b u := by
  rw [foldTime, foldTime, ← Real.smoothTransition_one_sub]
  cases b <;> simp <;> ring_nf

/-- Near its ends the arc stands still. -/
theorem foldTime_of_le (b : Bool) {u : ℝ} (hu : u ≤ 1 / 3) :
    foldTime b u = if b then 1 else 0 := by
  cases b
  · exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)
  · exact Real.smoothTransition.one_of_one_le (by simp; linarith)

theorem foldTime_of_ge (b : Bool) {u : ℝ} (hu : 2 / 3 ≤ u) :
    foldTime b u = if b then 0 else 1 := by
  cases b
  · exact Real.smoothTransition.one_of_one_le (by simp; linarith)
  · exact Real.smoothTransition.zero_of_nonpos (by simp; linarith)

theorem foldTime_eq_half_iff {b : Bool} {u : ℝ} : foldTime b u = 1 / 2 ↔ u = 1 / 2 := by
  rw [foldTime, Real.smoothTransition_eq_half_iff]
  cases b <;> simp <;> constructor <;> intro h <;> linarith

theorem contDiff_foldTime (b : Bool) : ContDiff ℝ ∞ (foldTime b) := by
  refine Real.smoothTransition.contDiff.comp ?_
  cases b
  · exact (contDiff_const.mul contDiff_id).sub contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul contDiff_id)

/-- In the middle the arc moves. -/
theorem hasDerivAt_foldTime_half (b : Bool) :
    HasDerivAt (foldTime b) (if b then -6 else 6) (1 / 2) := by
  have key : ∀ {g : ℝ → ℝ} {c : ℝ}, g (1 / 2) = 1 / 2 → HasDerivAt g c (1 / 2) →
      HasDerivAt (fun u => Real.smoothTransition (g u)) (2 * c) (1 / 2) := fun h h' =>
    HasDerivAt.comp (1 / 2 : ℝ) (h₂ := Real.smoothTransition)
      (h.symm ▸ Real.smoothTransition_hasDerivAt_half) h'
  cases b
  · exact (key (g := fun u => 3 * u - 1) (by norm_num)
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1)).congr_deriv (by norm_num)
  · exact (key (g := fun u => 2 - 3 * u) (by norm_num)
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).const_sub 2)).congr_deriv (by norm_num)

/-- The radii along the curves are smooth. -/
theorem contDiff_foldLevel (dir : σ → ℝ) : ∀ α, ContDiff ℝ ∞ (foldLevel dir α)
  | .inl _ => contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  | .inr b => by
    have hs : ContDiff ℝ ∞ fun s : ℝ => Real.sin (Real.pi * s) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    rw [show foldLevel dir (.inr b) = _ from funext (foldRadius_eq b)]
    exact contDiff_const.add (contDiff_const.mul hs)

/-- The places along the curves depend smoothly on time and parameter. -/
theorem contDiff_foldPlace (h : IsBornMotion cmp dir W i Γ 0) :
    ∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => foldPlace W Γ α q.1 q.2
  | .inl a => (h.motion.contDiff a).comp contDiff_fst
  | .inr b => h.contDiff.comp (contDiff_fst.prodMk ((contDiff_foldTime b).comp contDiff_snd))

theorem contDiff_foldCurve (h : IsBornMotion cmp dir W i Γ 0) (hφ : ContDiff ℝ ∞ φ)
    (α : σ ⊕ Bool) : ContDiff ℝ ∞ (foldCurve W dir Γ φ α) :=
  (contDiff_foldLevel dir α).prodMk ((contDiff_foldPlace h α).comp
    ((hφ.comp (contDiff_foldLevel dir α)).prodMk contDiff_id))

/-- The bounds of the radii of the two annuli. -/
theorem foldRadius_mem {b : Bool} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    foldRadius b u ∈ Icc (if b then 3 / 4 else 1 / 2 : ℝ) (if b then 1 else 5 / 8) := by
  obtain ⟨h₁, h₂⟩ := StatementNotions.radius_bounds hu
  cases b
  · exact h₁
  · exact h₂

/-- The radii stay in the shell, and away from its spheres off the ends of the parameter. -/
theorem foldLevel_mem (hd : ∀ a, dir a * dir a = 1) {η : ℝ} (hη : 0 ≤ η) (α : σ ⊕ Bool) {u : ℝ}
    (hu : u ∈ Icc η (1 - η)) : foldLevel dir α u ∈ Icc (1 / 2 + η / 4) (1 - η / 4) := by
  rcases α with a | b
  · show motionRadius (1 / 2) (dir a) u ∈ _
    rcases mul_self_eq_one_iff.1 (hd a) with e | e <;> simp only [motionRadius, e] <;>
      constructor <;> linarith [hu.1, hu.2]
  · have h1 := two_mul_le_sin hη hu
    have h2 := Real.sin_le_one (Real.pi * u)
    have hη' : η ≤ 1 / 2 := by linarith [hu.1, hu.2]
    show foldRadius b u ∈ _
    rw [foldRadius_eq]
    cases b <;> simp <;> constructor <;> linarith

theorem foldLevel_mem_Icc (hd : ∀ a, dir a * dir a = 1) (α : σ ⊕ Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : foldLevel dir α u ∈ Icc (1 / 2 : ℝ) 1 := by
  simpa using foldLevel_mem hd le_rfl α (u := u) (by simpa using hu)

/-- Near either end of the parameter the radius is near that of a sphere. -/
theorem foldLevel_ends (hd : ∀ a, dir a * dir a = 1) (α : σ ⊕ Bool) :
    (foldLevel dir α 0 = 1 / 2 ∧ (∀ u ∈ Icc (0 : ℝ) 1, foldLevel dir α u ≤ 1 / 2 + u) ∨
      foldLevel dir α 0 = 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ≤ foldLevel dir α u) ∧
    (foldLevel dir α 1 = 1 / 2 ∧ (∀ u ∈ Icc (0 : ℝ) 1, foldLevel dir α u ≤ 1 / 2 + (1 - u)) ∨
      foldLevel dir α 1 = 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, 1 - (1 - u) ≤ foldLevel dir α u) := by
  rcases α with a | b
  · obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends (1 / 2)
    simp only [foldLevel, Sum.elim_inl]
    rcases mul_self_eq_one_iff.1 (hd a) with e | e <;> simp only [e]
    · exact ⟨.inl ⟨p0, fun u hu => by simp only [motionRadius]; linarith [hu.1]⟩,
        .inr ⟨p1, fun u hu => by simp only [motionRadius]; linarith [hu.2]⟩⟩
    · exact ⟨.inr ⟨n0, fun u hu => by simp only [motionRadius]; linarith [hu.1]⟩,
        .inl ⟨n1, fun u hu => by simp only [motionRadius]; linarith [hu.2]⟩⟩
  · have h0 : ∀ u ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * u) ≤ 4 * u ∧
        Real.sin (Real.pi * u) ≤ 4 * (1 - u) := fun u hu => by
      have hs := Real.sin_le (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu.1)
      have hs' := Real.sin_le (x := Real.pi * (1 - u))
        (mul_nonneg Real.pi_pos.le (by linarith [hu.2]))
      rw [mul_sub, mul_one, Real.sin_pi_sub, ← mul_one_sub] at hs'
      constructor <;> nlinarith [Real.pi_le_four, hu.1, hu.2]
    have e : ∀ v : ℝ, foldLevel dir (.inr b) v = foldRadius b v := fun _ => rfl
    simp only [e, foldRadius_eq, mul_zero, mul_one, Real.sin_zero, Real.sin_pi, add_zero]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ⟨.inl ⟨trivial, fun u hu => by linarith [(h0 u hu).1, hu.1]⟩,
        .inl ⟨trivial, fun u hu => by linarith [(h0 u hu).2, hu.2]⟩⟩
    · exact ⟨.inr ⟨trivial, fun u hu => by linarith [(h0 u hu).1]⟩,
        .inr ⟨trivial, fun u hu => by linarith [(h0 u hu).2]⟩⟩

/-- The radius and the place of a curve move by themselves. -/
theorem deriv_foldCurve_fst (h : IsBornMotion cmp dir W i Γ 0) (hφ : ContDiff ℝ ∞ φ)
    (α : σ ⊕ Bool) (u : ℝ) :
    (deriv (foldCurve W dir Γ φ α) u).1 = deriv (foldLevel dir α) u :=
  (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).comp_hasDerivAt u
    ((contDiff_foldCurve h hφ α).differentiable (by simp) u).hasDerivAt).unique
    ((contDiff_foldLevel dir α).differentiable (by simp) u).hasDerivAt

/-- The radius of a curve stands still only in the middle of an annulus. -/
theorem eq_inr_of_deriv_foldLevel (hd : ∀ a, dir a * dir a = 1) {α : σ ⊕ Bool} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : deriv (foldLevel dir α) u = 0) :
    ∃ b, α = .inr b ∧ u = 1 / 2 := by
  rcases α with a | b
  · have e : deriv (foldLevel dir (.inl a)) u = dir a * (1 - 1 / 2) :=
      (hasDerivAt_motionRadius _ _ _).deriv
    rw [e] at h
    have := hd a
    rw [(mul_eq_zero.1 h).resolve_right (by norm_num)] at this
    norm_num at this
  · refine ⟨b, rfl, ?_⟩
    have e : deriv (foldLevel dir (.inr b)) u = _ := (hasDerivAt_foldRadius b u).deriv
    have hc : Real.cos (Real.pi * u) = 0 := by
      rw [e] at h
      have h0 : (if b then -(1 / 4) else 1 / 8 : ℝ) ≠ 0 := by cases b <;> norm_num
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h0)).resolve_left Real.pi_pos.ne'
    refine mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hu.1, mul_le_of_le_one_right Real.pi_pos.le hu.2⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_)
    rw [hc, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- The velocity in the middle of an annulus is that of the arc, up to a factor. -/
theorem deriv_foldCurve_half (h : IsBornMotion cmp dir W i Γ 0) (hφ : ContDiff ℝ ∞ φ) (b : Bool) :
    deriv (foldCurve W dir Γ φ (.inr b)) (1 / 2) = (0, (if b then -6 else 6 : ℝ) •
      deriv (Γ (φ (if b then 3 / 4 else 5 / 8))) (1 / 2)) := by
  have hR : HasDerivAt (foldRadius b) 0 (1 / 2) := by
    refine (hasDerivAt_foldRadius b (1 / 2)).congr_deriv ?_
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  have e1 : foldRadius b (1 / 2) = if b then 3 / 4 else 5 / 8 := by
    rw [foldRadius_eq, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    cases b <;> norm_num
  have e2 : foldTime b (1 / 2) = 1 / 2 := foldTime_eq_half_iff.2 rfl
  have hS := (((hφ.differentiable (by simp)) _).hasDerivAt.comp (1 / 2 : ℝ) hR).congr_deriv
    (mul_zero _)
  have hG : HasFDerivAt (fun q : ℝ × ℝ => Γ q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => Γ q.1 q.2) (φ (foldRadius b (1 / 2)), 1 / 2))
      (φ (foldRadius b (1 / 2)), 1 / 2) :=
    (h.contDiff.differentiable (by simp) _).hasFDerivAt
  have hline := hG.comp_hasDerivAt (1 / 2 : ℝ)
    ((hasDerivAt_const (1 / 2 : ℝ) (φ (foldRadius b (1 / 2)))).prodMk (hasDerivAt_id _))
  have hcurve := hG.comp_hasDerivAt_of_eq (1 / 2 : ℝ) (hS.prodMk (hasDerivAt_foldTime_half b))
    (Prod.ext rfl e2.symm)
  refine (hR.prodMk hcurve).deriv.trans (Prod.ext rfl ?_)
  rw [← e1, show deriv (Γ (φ (foldRadius b (1 / 2)))) (1 / 2) = _ from hline.deriv, ← map_smul]
  cases b <;> simp

/-- **The curves of a fold do not meet.** -/
theorem foldCurve_injective (h : IsBornMotion cmp dir W i Γ 0) (hφ : ∀ ρ, φ ρ ∈ Icc (0 : ℝ) 1)
    (α β : σ ⊕ Bool) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
    (hcomp : pairComp cmp i α = pairComp cmp i β)
    (e : foldCurve W dir Γ φ α u = foldCurve W dir Γ φ β v) : α = β ∧ u = v := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [foldCurve] at e1 e2
  rw [e1] at e2
  rcases α with a | b <;> rcases β with a' | b' <;>
    simp only [pairComp, Sum.elim_inl, Sum.elim_inr] at hcomp <;>
    simp only [foldPlace, Sum.elim_inl, Sum.elim_inr] at e2
  · obtain rfl := h.motion.injective a a' _ (hφ _) hcomp e2
    refine ⟨rfl, ?_⟩
    simp only [foldLevel, Sum.elim_inl, motionRadius, add_right_inj] at e1
    have hne : dir a * (1 - 1 / 2) ≠ 0 := mul_ne_zero
      (fun e0 => by simpa [e0] using h.motion.dir_sq a) (by norm_num)
    linarith [mul_left_cancel₀ hne e1]
  · exact absurd e2.symm (h.apart a hcomp _ (hφ _) _ (foldTime_mem b' v))
  · exact absurd e2 (h.apart a' hcomp.symm _ (hφ _) _ (foldTime_mem b u))
  · simp only [foldLevel, Sum.elim_inr] at e1
    obtain rfl : b = b' := by
      have h1 := foldRadius_mem (b := b) hu
      have h2 := foldRadius_mem (b := b') hv
      cases b <;> cases b' <;> simp at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨rfl, ?_⟩
    have hs : Real.sin (Real.pi * u) = Real.sin (Real.pi * v) := by
      rw [foldRadius_eq, foldRadius_eq] at e1
      have h0 : (if b then -(1 / 4) else 1 / 8 : ℝ) ≠ 0 := by cases b <;> norm_num
      exact mul_left_cancel₀ h0 (add_left_cancel e1)
    rcases eq_or_eq_of_sin_eq hu hv hs with rfl | rfl
    · rfl
    rw [foldTime_one_sub] at e2
    set t := foldTime b v with ht
    have hw := hφ (foldLevel dir (.inr b) v)
    rcases lt_trichotomy t (1 / 2) with hlt | heq | hlt
    · exact absurd e2.symm (h.symm_ne _ hw _ ⟨(foldTime_mem b v).1, hlt⟩)
    · have := foldTime_eq_half_iff.1 heq
      rw [this]; norm_num
    · refine absurd ?_ (h.symm_ne _ hw (1 - t) ⟨by linarith [(foldTime_mem b v).2], by linarith⟩)
      rwa [sub_sub_cancel]

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}

/-- The ends of the curves of a fold are the parallels and the ends of the arc. -/
theorem foldCurve_end (h : IsBornMotion cmp dir W i Γ 0) (hφ : IsSchedule (1 / 2) φ x y)
    (α : σ ⊕ Bool) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    (∃ a, pairComp cmp i α = pairComp cmp i a ∧
      foldCurve W dir Γ φ α u = (1 / 2, pairPath W Γ a x) ∧
        0 < pairDir dir a * (deriv (foldCurve W dir Γ φ α) u).1) ∨
    ∃ a, pairComp cmp i α = pairComp cmp i a ∧ foldCurve W dir Γ φ α u = (1, pairPath W Γ a y) ∧
      0 < pairDir dir a * (deriv (foldCurve W dir Γ φ α) u).1 := by
  obtain ⟨hφr, hφ1⟩ := hφ.ends
  rw [deriv_foldCurve_fst h hφ.contDiff]
  rcases α with a | b
  · obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends (1 / 2)
    have hd : 0 < pairDir dir (.inl a) * deriv (foldLevel dir (.inl a)) u := by
      have e : deriv (foldLevel dir (.inl a)) u = dir a * (1 - 1 / 2) :=
        (hasDerivAt_motionRadius _ _ _).deriv
      rw [e]
      show 0 < dir a * _
      rw [← mul_assoc, h.motion.dir_sq]
      norm_num
    have key : ∀ ρ, motionRadius (1 / 2) (dir a) u = ρ →
        foldCurve W dir Γ φ (.inl a) u = (ρ, W a (φ ρ)) := fun ρ e => by
      simp only [foldCurve, foldLevel, foldPlace, Sum.elim_inl, e]
    rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e <;> rcases hu with rfl | rfl
    · exact .inl ⟨.inl a, rfl, by rw [key _ (by rw [e, p0]), hφr]; rfl, hd⟩
    · exact .inr ⟨.inl a, rfl, by rw [key _ (by rw [e, p1]), hφ1]; rfl, hd⟩
    · exact .inr ⟨.inl a, rfl, by rw [key _ (by rw [e, n0]), hφ1]; rfl, hd⟩
    · exact .inl ⟨.inl a, rfl, by rw [key _ (by rw [e, n1]), hφr]; rfl, hd⟩
  · have hd : deriv (foldLevel dir (.inr b)) u = _ := (hasDerivAt_foldRadius b u).deriv
    have hR : foldLevel dir (.inr b) u = if b then 1 else 1 / 2 := by
      show foldRadius b u = _
      rw [foldRadius_eq]
      rcases hu with rfl | rfl <;> simp
    have hT : foldTime b u = if b then 1 - u else u := by
      rcases hu with rfl | rfl
      · rw [foldTime_of_le b (by norm_num)]; simp
      · rw [foldTime_of_ge b (by norm_num)]; simp
    have he : foldCurve W dir Γ φ (.inr b) u =
        (if b then 1 else 1 / 2, Γ (φ (if b then 1 else 1 / 2)) (if b then 1 - u else u)) := by
      rw [foldCurve, hR, foldPlace, Sum.elim_inr, hT]
    rw [he, hd]
    cases b
    · refine .inl ⟨.inr (decide (u = 0)), rfl, ?_, ?_⟩ <;> rcases hu with rfl | rfl <;>
        simp [pairPath, pairDir, ← hφr, Real.pi_pos]
    · refine .inr ⟨.inr (decide (u = 1)), rfl, ?_, ?_⟩ <;> rcases hu with rfl | rfl <;>
        simp [pairPath, pairDir, ← hφ1, Real.pi_pos]

/-- Every parallel and every end of the arc is an end below and above. -/
theorem exists_foldCurve_end (h : IsMotion cmp dir W) (hφ : IsSchedule (1 / 2) φ x y)
    (a : σ ⊕ Bool) :
    (∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ pairComp cmp i α = pairComp cmp i a ∧
      foldCurve W dir Γ φ α u = (1 / 2, pairPath W Γ a x)) ∧
    ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ pairComp cmp i α = pairComp cmp i a ∧
      foldCurve W dir Γ φ α u = (1, pairPath W Γ a y) := by
  obtain ⟨hφr, hφ1⟩ := hφ.ends
  rcases a with a | b
  · obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends (1 / 2)
    have key : ∀ ρ u, motionRadius (1 / 2) (dir a) u = ρ →
        foldCurve W dir Γ φ (.inl a) u = (ρ, W a (φ ρ)) := fun ρ u e => by
      simp only [foldCurve, foldLevel, foldPlace, Sum.elim_inl, e]
    rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e
    · exact ⟨⟨.inl a, 0, .inl rfl, rfl, by rw [key _ _ (by rw [e, p0]), hφr]; rfl⟩,
        .inl a, 1, .inr rfl, rfl, by rw [key _ _ (by rw [e, p1]), hφ1]; rfl⟩
    · exact ⟨⟨.inl a, 1, .inr rfl, rfl, by rw [key _ _ (by rw [e, n1]), hφr]; rfl⟩,
        .inl a, 0, .inl rfl, rfl, by rw [key _ _ (by rw [e, n0]), hφ1]; rfl⟩
  · have hR : ∀ b' u, (u = 0 ∨ u = 1) → foldRadius b' u = if b' then 1 else 1 / 2 := by
      rintro b' u (rfl | rfl) <;> rw [foldRadius_eq] <;> simp
    have hT : ∀ b', foldTime b' 0 = (if b' then 1 else 0) ∧ foldTime b' 1 = if b' then 0 else 1 :=
      fun b' => ⟨foldTime_of_le b' (by norm_num), foldTime_of_ge b' (by norm_num)⟩
    have key : ∀ b' u, (u = 0 ∨ u = 1) → foldCurve W dir Γ φ (.inr b') u =
        (if b' then 1 else 1 / 2, Γ (φ (if b' then 1 else 1 / 2)) (foldTime b' u)) :=
      fun b' u hu => by
        rw [← hR b' u hu]; rfl
    cases b
    · exact ⟨⟨.inr false, 1, .inr rfl, rfl, by
          rw [key _ _ (.inr rfl), (hT _).2]; simp [pairPath, ← hφr]⟩,
        .inr true, 0, .inl rfl, rfl, by
          rw [key _ _ (.inl rfl), (hT _).1]; simp [pairPath, ← hφ1]⟩
    · exact ⟨⟨.inr false, 0, .inl rfl, rfl, by
          rw [key _ _ (.inl rfl), (hT _).1]; simp [pairPath, ← hφr]⟩,
        .inr true, 1, .inr rfl, rfl, by
          rw [key _ _ (.inr rfl), (hT _).2]; simp [pairPath, ← hφ1]⟩

/-- **Folds have diagrams**, if the vector `I` is not tangent in the middles of the annuli. -/
theorem exists_foldDiagram [Fintype σ] (h : IsBornMotion cmp dir W i Γ 0)
    (hφ : IsSchedule (1 / 2) φ x y)
    (hre : ∀ b : Bool, (deriv (Γ (φ (if b then 3 / 4 else 5 / 8))) (1 / 2)).re ≠ 0)
    (hK : IsPlaced T K (pairComp cmp i) (fun a => pairPath W Γ a x) (pairDir dir))
    (hK' : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a y) (pairDir dir)) :
    ∃ D : Diagram (fun _ : Unit => K) K', (∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      D.surface.HasShape T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)) := by
  refine exists_diagram_of_placed hK hK' (by norm_num) (contDiff_foldCurve h hφ.contDiff)
    (fun α u hu => ?_) (fun α u hu => ?_) (fun α u hu h0 => ?_)
    (foldCurve_injective h hφ.mem) (fun α u hu => foldCurve_end h hφ α hu)
    (fun a => (exists_foldCurve_end h.motion hφ a).1)
    fun a => (exists_foldCurve_end h.motion hφ a).2
  · exact foldLevel_mem_Icc h.motion.dir_sq α hu
  · have hη : 0 < min u (1 - u) := lt_min hu.1 (by linarith [hu.2])
    have := foldLevel_mem h.motion.dir_sq hη.le α (u := u)
      ⟨min_le_left _ _, by linarith [min_le_right u (1 - u)]⟩
    exact ⟨lt_of_lt_of_le (by linarith) this.1, lt_of_le_of_lt this.2 (by linarith)⟩
  · rw [deriv_foldCurve_fst h hφ.contDiff] at h0
    obtain ⟨b, rfl, rfl⟩ := eq_inr_of_deriv_foldLevel h.motion.dir_sq hu h0
    rw [deriv_foldCurve_half h hφ.contDiff, Complex.smul_re, smul_eq_mul]
    exact mul_ne_zero (by cases b <;> norm_num) (hre b)

/-- Near the ends of the parameter a schedule has its end values along every curve. -/
theorem exists_foldRest (hd : ∀ a, dir a * dir a = 1) (hφ : IsSchedule (1 / 2) φ x y) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 3), ∀ ε ≤ η, ∀ α : σ ⊕ Bool, ∃ x₀ x₁,
      ((foldLevel dir α 0 = 1 / 2 ∧ x₀ = x) ∨ (foldLevel dir α 0 = 1 ∧ x₀ = y)) ∧
      ((foldLevel dir α 1 = 1 / 2 ∧ x₁ = x) ∨ (foldLevel dir α 1 = 1 ∧ x₁ = y)) ∧
      (∀ u ∈ Icc 0 ε, φ (foldLevel dir α u) = x₀) ∧
      ∀ u ∈ Icc (1 - ε) 1, φ (foldLevel dir α u) = x₁ := by
  obtain ⟨δ, hδ, lo, hi⟩ := hφ.exists_margin
  refine ⟨min δ (1 / 4), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun ε hε α => ?_⟩
  have hεδ := hε.trans (min_le_left _ _)
  have hε4 := hε.trans (min_le_right _ _)
  obtain ⟨h0, h1⟩ := foldLevel_ends hd α
  obtain ⟨x₀, e₀, k₀⟩ : ∃ x₀, ((foldLevel dir α 0 = 1 / 2 ∧ x₀ = x) ∨
      (foldLevel dir α 0 = 1 ∧ x₀ = y)) ∧ ∀ u ∈ Icc 0 ε, φ (foldLevel dir α u) = x₀ := by
    rcases h0 with ⟨e, h⟩ | ⟨e, h⟩
    · exact ⟨x, .inl ⟨e, rfl⟩, fun u hu => lo _ (by
        linarith [h u ⟨hu.1, by linarith [hu.2]⟩, hu.2])⟩
    · exact ⟨y, .inr ⟨e, rfl⟩, fun u hu => hi _ (by
        linarith [h u ⟨hu.1, by linarith [hu.2]⟩, hu.2])⟩
  obtain ⟨x₁, e₁, k₁⟩ : ∃ x₁, ((foldLevel dir α 1 = 1 / 2 ∧ x₁ = x) ∨
      (foldLevel dir α 1 = 1 ∧ x₁ = y)) ∧ ∀ u ∈ Icc (1 - ε) 1, φ (foldLevel dir α u) = x₁ := by
    rcases h1 with ⟨e, h⟩ | ⟨e, h⟩
    · exact ⟨x, .inl ⟨e, rfl⟩, fun u hu => lo _ (by
        linarith [h u ⟨by linarith [hu.1], hu.2⟩, hu.1])⟩
    · exact ⟨y, .inr ⟨e, rfl⟩, fun u hu => hi _ (by
        linarith [h u ⟨by linarith [hu.1], hu.2⟩, hu.1])⟩
  exact ⟨x₀, x₁, e₀, e₁, k₀, k₁⟩

/-- The place of a curve stands still near the ends of its parameter. -/
theorem foldPlace_of_le (W : σ → ℝ → ℂ) (Γ : ℝ → ℝ → ℂ) (α : σ ⊕ Bool) (s : ℝ) {u : ℝ}
    (hu : u ≤ 1 / 3) : foldPlace W Γ α s u = foldPlace W Γ α s 0 := by
  rcases α with a | b
  · rfl
  · simp only [foldPlace, Sum.elim_inr, foldTime_of_le b hu,
      foldTime_of_le b (u := 0) (by norm_num)]

theorem foldPlace_of_ge (W : σ → ℝ → ℂ) (Γ : ℝ → ℝ → ℂ) (α : σ ⊕ Bool) (s : ℝ) {u : ℝ}
    (hu : 2 / 3 ≤ u) : foldPlace W Γ α s u = foldPlace W Γ α s 1 := by
  rcases α with a | b
  · rfl
  · simp only [foldPlace, Sum.elim_inr, foldTime_of_ge b hu,
      foldTime_of_ge b (u := 1) (by norm_num)]

/-- **The curves of a fold have straight ends.** -/
theorem hasStraightEnds_foldCurve (hd : ∀ a, dir a * dir a = 1) (hφ : IsSchedule (1 / 2) φ x y) :
    HasStraightEnds (1 / 2) (foldCurve W dir Γ φ) := by
  obtain ⟨η, hη, hrest⟩ := exists_foldRest hd hφ
  refine ⟨η, ⟨hη.1, by linarith [hη.2]⟩, η / 8, by linarith [hη.1], fun α => ?_⟩
  obtain ⟨x₀, x₁, e₀, e₁, k₀, k₁⟩ := hrest η le_rfl α
  refine ⟨e₀.imp And.left And.left, e₁.imp And.left And.left, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · have := foldLevel_mem hd hη.1.le α hu
    have e : (foldCurve W dir Γ φ α u).1 = foldLevel dir α u := rfl
    exact ⟨by linarith [this.1, hη.1], by linarith [this.2, hη.1]⟩
  · show foldPlace W Γ α _ u = foldPlace W Γ α _ 0
    rw [k₀ u hu, k₀ 0 ⟨le_rfl, hη.1.le⟩, foldPlace_of_le _ _ _ _ (by linarith [hu.2, hη.2])]
  · show foldPlace W Γ α _ u = foldPlace W Γ α _ 1
    rw [k₁ u hu, k₁ 1 ⟨by linarith [hη.1], le_rfl⟩,
      foldPlace_of_ge _ _ _ _ (by linarith [hu.1, hη.2])]

/-- The folds between two schedules are an embedded family. -/
theorem exists_isEmbeddedFamily_fold (h : IsBornMotion cmp dir W i Γ 0)
    (hφ : IsSchedule (1 / 2) φ x y) (hψ : IsSchedule (1 / 2) ψ x y) :
    ∃ η, IsEmbeddedFamily (pairComp cmp i) (1 / 2) η fun α s =>
      foldCurve W dir Γ (fun ρ => (1 - s) * φ ρ + s * ψ ρ) α := by
  obtain ⟨η₁, hη₁, r₁⟩ := exists_foldRest h.motion.dir_sq hφ
  obtain ⟨η₂, hη₂, r₂⟩ := exists_foldRest h.motion.dir_sq hψ
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁.1 hη₂.1
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ, (1 - s) * φ ρ + s * ψ ρ ∈ Icc (0 : ℝ) 1 := fun s hs ρ =>
    (convex_Icc (0 : ℝ) 1) (hφ.mem ρ) (hψ.mem ρ) (by linarith [hs.2]) hs.1 (by ring)
  have hsm : ∀ s : ℝ, ContDiff ℝ ∞ fun ρ => (1 - s) * φ ρ + s * ψ ρ := fun s =>
    (contDiff_const.mul hφ.contDiff).add (contDiff_const.mul hψ.contDiff)
  refine ⟨η, fun α => ?_, fun α s hs u hu => ?_, fun α s hs u hu => ?_, fun α s hs u hu h0 => ?_,
    fun s hs α β u hu v hv => foldCurve_injective h (hmem s hs) α β u hu v hv,
    fun α u hu hu' s s' => Prod.ext rfl ?_⟩
  · have hm := (contDiff_foldLevel dir α).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact hm.prodMk ((contDiff_foldPlace h α).comp ((((contDiff_const.sub contDiff_fst).mul
      (hφ.contDiff.comp hm)).add (contDiff_fst.mul (hψ.contDiff.comp hm))).prodMk contDiff_snd))
  · exact foldLevel_mem_Icc h.motion.dir_sq α hu
  · have := foldLevel_mem h.motion.dir_sq hη.le α hu
    exact ⟨lt_of_lt_of_le (by linarith) this.1, lt_of_le_of_lt this.2 (by linarith)⟩
  · have h1 := deriv_foldCurve_fst h (hsm s) α u
    rw [h0] at h1
    obtain ⟨b, rfl, rfl⟩ := eq_inr_of_deriv_foldLevel h.motion.dir_sq hu h1.symm
    rw [deriv_foldCurve_half h (hsm s)] at h0
    exact smul_ne_zero (by cases b <;> norm_num) (h.middle _ (hmem s hs _)) (congrArg Prod.snd h0)
  · show foldPlace W Γ α ((1 - s) * φ _ + s * ψ _) u = foldPlace W Γ α ((1 - s') * φ _ + s' * ψ _) u
    obtain ⟨x₀, x₁, e₀, e₁, k₀, k₁⟩ := r₁ η (min_le_left _ _) α
    obtain ⟨y₀, y₁, e₀', e₁', k₀', k₁'⟩ := r₂ η (min_le_right _ _) α
    have same : ∀ {ρ a b : ℝ}, ((ρ = 1 / 2 ∧ a = x) ∨ (ρ = 1 ∧ a = y)) →
        ((ρ = 1 / 2 ∧ b = x) ∨ (ρ = 1 ∧ b = y)) → a = b := by
      rintro ρ a b (⟨e, rfl⟩ | ⟨e, rfl⟩) (⟨e', rfl⟩ | ⟨e', rfl⟩)
      · rfl
      · norm_num [e] at e'
      · norm_num [e] at e'
      · rfl
    rcases not_and_or.1 hu' with h' | h' <;> rw [not_le] at h'
    · rw [k₀ u ⟨hu.1, h'.le⟩, k₀' u ⟨hu.1, h'.le⟩, same e₀ e₀']
      ring_nf
    · rw [k₁ u ⟨h'.le, hu.2⟩, k₁' u ⟨h'.le, hu.2⟩, same e₁ e₁']
      ring_nf

end Shape

open Shape

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}
  {R : Type} [CommRing R] {N : ℕ}

/-- **Schedules with equal ends give folds equal maps**, where swept diagrams ignore their
framings. -/
theorem Theory.totalMap_eq_of_foldSchedules (A : Theory.{0} R N) (hF : A.IgnoresSweptFields T)
    [Finite σ] (h : IsBornMotion cmp dir W i Γ 0) (hφ : IsSchedule (1 / 2) φ x y)
    (hψ : IsSchedule (1 / 2) ψ x y) (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hD : D.surface.HasShape T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)))
    (hD' : D'.surface.HasShape T (ofCurves (pairComp cmp i) (foldCurve W dir Γ ψ))) :
    A.totalMap D' = A.totalMap D := by
  obtain ⟨η, hη⟩ := exists_isEmbeddedFamily_fold h hφ hψ
  exact A.totalMap_eq_of_embeddedFamily hF (by norm_num) hη
    (by simpa using hasStraightEnds_foldCurve (W := W) (Γ := Γ) h.motion.dir_sq hψ) D D'
    (fun q _ => hb q) (fun q _ => hb' q) (by simpa using hD.isSweptBy)
    (by simpa using hD'.isSweptBy)

end Lasagna

end
