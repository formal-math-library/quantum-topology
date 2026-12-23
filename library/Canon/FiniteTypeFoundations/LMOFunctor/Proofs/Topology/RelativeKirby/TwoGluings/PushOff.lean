/-
Closed components pushed along tubes of theirs.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Gluings
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings.Families
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Pushing the closed components

The closed components of a framed tangle, seen as a framed link, are pushed by moves along tubes
with their framing numbers as far as these stay in the box off the arcs.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_pushed`
-/

open Set
open Canon.Link (tubeVector)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a k : ℕ}

/-- The framing of such a link is related to the framing of the closed component. -/
theorem circles_framing {S : FramedTangleB a k} {L : Canon.SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin k}
    (h : ∀ j t, L.curve j t = spaceEquiv (S.circle (e j) t) ∧
      ∃ c d : ℝ, 0 < c ∧ L.framing j t =
        spaceEquiv (c • S.circleFrame (e j) t + d • deriv (S.circle (e j)) t))
    (j : Fin L.numComponents) :
    Canon.AreFramingsHomotopic (L.curve j) (fun t => spaceEquiv (S.circleFrame (e j) t))
      (L.framing j) := by
  have hcurve : L.curve j = fun t => spaceEquiv (S.circle (e j) t) := funext fun t => (h j t).1
  have hS : Canon.IsFraming (L.curve j) fun t => spaceEquiv (S.circleFrame (e j) t) := by
    simpa [hcurve, TangleB.negParam] using isFraming_circle S (e j) false
  refine areFramingsHomotopic_of_multiple hS (L.isFraming j) fun t => ?_
  obtain ⟨-, c, d, hc, hf⟩ := h j t
  rw [hcurve, deriv_spaceEquiv ((S.circle_contDiff _).differentiable (by simp) t), hf]
  exact IsPositiveMultiple.map spaceEquiv.toLinearEquiv.toLinearMap ⟨c, d, hc, rfl⟩

/-- **The closed components are pushed along tubes with their framing numbers.** -/
theorem exists_pushed {S : FramedTangleB a k} {L : Canon.SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin k}
    (h : ∀ j t, L.curve j t = spaceEquiv (S.circle (e j) t) ∧
      ∃ c d : ℝ, 0 < c ∧ L.framing j t =
        spaceEquiv (c • S.circleFrame (e j) t + d • deriv (S.circle (e j)) t))
    {ρ : Fin L.numComponents → ℝ × ℂ → E}
    (hρ : L.toLink.HasTubeFramings ρ L.framingNumber) {c : ℝ} (hc : 0 ≤ c)
    (hbox : ∀ l t, ∀ r ∈ Icc 0 c,
      spaceEquiv.symm (ρ l (t, (r : ℂ))) ∈ TangleB.openBox S.width S.height ∧
        ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, S.arc i u ≠ spaceEquiv.symm (ρ l (t, (r : ℂ)))) :
    ∃ P : FramedTangleB a k, P.width = S.width ∧ P.height = S.height ∧ P.arc = S.arc ∧
      P.arcFrame = S.arcFrame ∧
      (∀ l t, spaceEquiv (P.circle (e l) t) = ρ l (t, (c : ℂ)) ∧
        spaceEquiv (P.circleFrame (e l) t) = fderiv ℝ (ρ l) (t, (c : ℂ)) (0, 1)) ∧
      Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k, P⟩ := by
  obtain ⟨hT, -⟩ := id hρ
  let γ (j : Fin k) (r t : ℝ) : ℝ × ℝ × ℝ := spaceEquiv.symm (ρ (e.symm j) (t, (r : ℂ)))
  let ν (j : Fin k) (r t : ℝ) : ℝ × ℝ × ℝ :=
    spaceEquiv.symm (fderiv ℝ (ρ (e.symm j)) (t, (r : ℂ)) (0, 1))
  have hι : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, (p.1 : ℂ)) :=
    contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  have hγ : ∀ j, ContDiff ℝ ∞ (Function.uncurry (γ j)) := fun j =>
    spaceEquiv.symm.contDiff.comp ((hT.smooth _).comp hι)
  have hν : ∀ j, ContDiff ℝ ∞ (Function.uncurry (ν j)) := fun j =>
    spaceEquiv.symm.contDiff.comp
      ((((hT.smooth _).fderiv_right (by norm_num)).comp hι).clm_apply contDiff_const)
  have hνp : ∀ j r, Function.Periodic (ν j r) 1 := fun j r t => by
    have e1 : (fun p : ℝ × ℂ => ρ (e.symm j) (p + (1, 0))) = ρ (e.symm j) := funext fun p => by
      show ρ _ (p.1 + 1, p.2 + 0) = _
      rw [add_zero, hT.periodic]
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := ρ (e.symm j)) (x := (t, (r : ℂ)))
      ((1 : ℝ), (0 : ℂ))
    rw [e1] at h1
    show spaceEquiv.symm _ = spaceEquiv.symm _
    rw [h1]
    simp
  have hd : ∀ j r t, deriv (γ j r) t =
      spaceEquiv.symm (fderiv ℝ (ρ (e.symm j)) (t, (r : ℂ)) (1, 0)) := fun j r t =>
    (spaceEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((hT.smooth _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (r : ℂ))))).deriv
  have hnd : ∀ j r t, deriv (γ j r) t ≠ 0 ∧ ∀ d : ℝ, ν j r t ≠ d • deriv (γ j r) t := by
    refine fun j r t => ⟨fun h0 => ?_, fun d he => ?_⟩
    · rw [hd] at h0
      have := (hT.deriv_bijective _ _).1
        ((spaceEquiv.symm.injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
      simp at this
    · rw [hd, ← map_smul, ← map_smul] at he
      have := (hT.deriv_bijective _ _).1 (spaceEquiv.symm.injective he)
      simp at this
  have hinj : ∀ j j' r, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      γ j r t = γ j' r t' → j = j' ∧ t = t' := fun j j' r t ht t' ht' he => by
    obtain ⟨hj, -, n, hn⟩ := hT.eq_imp _ _ _ _ (spaceEquiv.symm.injective he)
    refine ⟨e.symm.injective hj, ?_⟩
    change t' = t + n at hn
    have h1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [ht.2, ht'.1])
    have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith [ht.1, ht'.2])
    obtain rfl : n = 0 := by omega
    simpa using hn.symm
  have hin : ∀ j, ∀ r ∈ Icc 0 c, ∀ t, γ j r t ∈ TangleB.openBox S.width S.height ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, S.arc i u ≠ γ j r t := fun j r hr t => hbox _ t r hr
  let pushed (r : ℝ) (hr : r ∈ Icc 0 c) : FramedTangleB a k :=
    { width := S.width
      height := S.height
      width_pos := S.width_pos
      height_pos := S.height_pos
      arc := S.arc
      circle := fun j => γ j r
      arc_contDiff := S.arc_contDiff
      circle_contDiff := fun j => (hγ j).comp ((contDiff_const (c := r)).prodMk contDiff_id)
      circle_periodic := fun j t => congrArg spaceEquiv.symm (hT.periodic _ t _)
      arc_deriv_ne_zero := S.arc_deriv_ne_zero
      circle_deriv_ne_zero := fun j t => (hnd j r t).1
      arc_injective := S.arc_injective
      circle_injective := fun j j' => hinj j j' r
      arc_ne_circle := fun i j t ht t' => (hin j r hr t').2 i t ht
      arc_mem_openBox := S.arc_mem_openBox
      circle_mem_openBox := fun j t => (hin j r hr t).1
      arc_zero_mem := S.arc_zero_mem
      arc_one_mem := S.arc_one_mem
      arcFrame := S.arcFrame
      circleFrame := fun j => ν j r
      arcFrame_not_tangent := S.arcFrame_not_tangent
      arcFrame_zero := S.arcFrame_zero
      arcFrame_one := S.arcFrame_one
      arcFrame_contDiff := S.arcFrame_contDiff
      circleFrame_not_tangent := fun j t => (hnd j r t).2
      circleFrame_periodic := fun j => hνp j r
      circleFrame_contDiff := fun j => (hν j).comp ((contDiff_const (c := r)).prodMk contDiff_id) }
  refine ⟨pushed c (right_mem_Icc.2 hc), rfl, rfl, rfl, rfl, fun l t => ?_,
    (Relation.EqvGen.rel _ (⟨k, pushed 0 (left_mem_Icc.2 hc)⟩ : Σ n, FramedTangleB a n)
      ?_).trans _ _ _ (.rel _ _ ?_)⟩
  · show spaceEquiv (γ (e l) c t) = _ ∧ spaceEquiv (ν (e l) c t) = _
    simp [γ, ν]
  · refine tangleMove_of_framings (Equiv.refl _) (fun _ => false) rfl rfl
      (fun i t _ => ⟨rfl, IsPositiveMultiple.refl _ _⟩) (fun j t => ?_) fun j => ?_
    · refine spaceEquiv.injective ?_
      show spaceEquiv (γ j 0 t) = _
      simp only [γ, Complex.ofReal_zero, ContinuousLinearEquiv.apply_symm_apply, hT.core,
        (h _ _).1, Equiv.apply_symm_apply, TangleB.negParam, Bool.false_eq_true, if_false]
    · obtain ⟨l, rfl⟩ := e.surjective j
      have hw := fun i => hT.isFraming_tubeVector i
      have hnum := Canon.SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking
        (F := ⟨L.toLink, tubeVector ρ, hw⟩) l (hρ.hasPushOffLinking l)
      have h1 := (circles_framing h l).trans
        (Canon.SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq L.isFraming hw l
          hnum.symm)
      rw [funext fun t => (h l t).1, show tubeVector ρ l = fun t =>
        fderiv ℝ (ρ l) (t, 0) (0, 1) from rfl] at h1
      simpa [TangleB.negParam, pushed, ν] using h1
  · refine tangleMove_of_family (Equiv.refl _) (fun _ => false) rfl rfl
      (fun i t _ => ⟨rfl, IsPositiveMultiple.refl _ _⟩) (fun j s => γ j (s * c))
      (fun j s => ν j (s * c))
      (fun j => (hγ j).comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
      (fun j => (hν j).comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
      (fun j s _ t => congrArg spaceEquiv.symm (hT.periodic _ t _)) (fun j s _ => hνp j _)
      (fun j s _ => hnd j _) (fun j j' s _ => hinj j j' _)
      (fun j s hs => hin j _ ⟨mul_nonneg hs.1 hc, mul_le_of_le_one_left hc hs.2⟩)
      (fun j t => ?_) fun j t => ?_
    · simp [pushed, TangleB.negParam]
    · simp [pushed]

end FiniteTypeFoundations.RelativeKirby

end
