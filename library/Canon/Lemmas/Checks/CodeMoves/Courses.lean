/-
Courses of codes with fewer crossings, and changes of parameter.
-/
import Canon.Lemmas.Diagram.Layout.Course
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Restricting a course

If the strands of one code are those of another one pulled straight through some crossings, a
course of the larger code restricts to the smaller one.  A course stays one under numberings of
the circles and changes of parameter.

## Main results

* `Checks.CodeMoves.isCourse_of_exits`: the restriction of a course.
* `Checks.CodeMoves.isCourse_of_reparam`: a course after a change of parameter.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace Checks.CodeMoves

variable {k k' : ℕ} {Z X : PD} {o : Z.Orientation} {o' : X.Orientation} {comp : Z.Dart → Fin k}
  {par : Z.Dart → ℝ}

/-- Along a path straight through the crossings of a list a course meets no other crossing. -/
theorem exists_step_of_exits (h : IsCourse o comp par) {cs : List Z.Crossing} {x y : Z.Dart}
    (hxy : Exits Z cs x y) : ∀ d, o.out d = true → Z.edge d = x → ∃ δ > 0,
      SameParam (comp y) (comp d) (par y) (par d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, ∀ e : Z.Dart, e.1 ∉ cs →
          ¬ SameParam (comp e) (comp d) (par e) (par d + θ) := by
  induction hxy with
  | done hx =>
    rintro d hd rfl
    obtain ⟨δ, hδ, hs, hfree⟩ := h.step d hd
    exact ⟨δ, hδ, hs, fun θ hθ e _ => hfree θ hθ e⟩
  | @step x y hx _ ih =>
    rintro d hd rfl
    obtain ⟨δ, hδ, hs, hfree⟩ := h.step d hd
    obtain ⟨ε, hε, hs', hfree'⟩ :=
      ih (Z.opp (Z.edge d)) (by rw [o.out_opp, o.out_edge, hd]; rfl) rfl
    rw [(h.opp _).1, (h.opp _).2] at hs' hfree'
    refine ⟨δ + ε, by linarith, ?_, fun θ hθ e he hes => ?_⟩
    · have := hs'.trans (hs.add_right ε)
      rwa [add_assoc] at this
    · rcases lt_trichotomy θ δ with hlt | rfl | hgt
      · exact hfree θ ⟨hθ.1, hlt⟩ e hes
      · rcases h.eq_or_eq_opp (hes.trans hs.symm) with rfl | rfl
        exacts [he hx, he hx]
      · refine hfree' (θ - δ) ⟨by linarith, by linarith [hθ.2]⟩ e he (hes.trans ?_)
        have := (hs.add_right (θ - δ)).symm
        rwa [add_assoc, add_sub_cancel] at this

/-- **A course restricts to a code with fewer crossings**, the strands of which are pulled straight
through the crossings of the list. -/
theorem isCourse_of_exits (h : IsCourse o comp par) {cs : List Z.Crossing} {g : X.Dart → Z.Dart}
    (hg : Function.Injective g) (hopp : ∀ d, g (X.opp d) = Z.opp (g d))
    (hout : ∀ d, o.out (g d) = o'.out d) (hcs : ∀ d, (g d).1 ∉ cs)
    (hex : ∀ d, o'.out d = true → Exits Z cs (Z.edge (g d)) (g (X.edge d))) :
    IsCourse o' (fun d => comp (g d)) fun d => par (g d) where
  opp d := by
    rw [hopp]
    exact h.opp _
  inj d e hs ho := hg (h.inj _ _ hs (by rw [hout, hout, ho]))
  step d hd := by
    obtain ⟨δ, hδ, hs, hfree⟩ := exists_step_of_exits h (hex d hd) (g d) (by rw [hout, hd]) rfl
    exact ⟨δ, hδ, hs, fun θ hθ e => hfree θ hθ (g e) (hcs e)⟩

/-- **A course stays one** under a numbering of the circles and changes of parameter. -/
theorem isCourse_of_reparam {comp : X.Dart → Fin k} {par : X.Dart → ℝ} (h : IsCourse o' comp par)
    {comp' : X.Dart → Fin k'} {par' : X.Dart → ℝ}
    (hopp : ∀ d, comp' (X.opp d) = comp' d ∧ par' (X.opp d) = par' d) {σ : Fin k → Fin k'}
    (hσ : Function.Injective σ) {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d)) :
    IsCourse o' comp' par' where
  opp := hopp
  inj d e hs ho := by
    obtain ⟨hc, hq⟩ := (hplace d).trans (hs.trans (hplace e).symm)
    exact h.inj d e ((sameParam_reparam_iff hφ).1 ⟨hσ hc, hq⟩) ho
  step d hd := by
    obtain ⟨δ, hδ, hs, hfree⟩ := h.step d hd
    obtain ⟨hcd, q, hq⟩ := hplace d
    have hmono := (hφ (comp d)).strictMono
    refine ⟨φ (comp d) (par d + δ) - φ (comp d) (par d),
      sub_pos.2 (hmono (by linarith)), ?_, fun θ hθ e hes => ?_⟩
    · refine (hplace (X.edge d)).symm.trans ?_
      obtain ⟨hce, n, hn⟩ := hs
      refine ⟨(congrArg σ hce).trans hcd, n + q, ?_⟩
      rw [hce, show par (X.edge d) = par d + δ + n * (2 * Real.pi) by linarith,
        (hφ _).add_int_mul]
      push_cast
      linarith
    · obtain ⟨s, hs1⟩ : ∃ s, φ (comp d) s = φ (comp d) (par d) + θ :=
        ⟨Function.invFun (φ (comp d)) (φ (comp d) (par d) + θ), (hφ _).apply_invFun _⟩
      have h1 : par d < s := hmono.lt_iff_lt.1 (by rw [hs1]; linarith [hθ.1])
      have h2 : s < par d + δ := hmono.lt_iff_lt.1 (by rw [hs1]; linarith [hθ.2])
      refine hfree (s - par d) ⟨by linarith, by linarith⟩ e ?_
      rw [add_sub_cancel]
      obtain ⟨hc, m, hm⟩ := (hplace e).trans hes
      rw [← hcd] at hc
      refine (sameParam_reparam_iff hφ).1 ⟨hσ hc, m - q, ?_⟩
      rw [hs1]
      push_cast
      linarith

end Checks.CodeMoves
