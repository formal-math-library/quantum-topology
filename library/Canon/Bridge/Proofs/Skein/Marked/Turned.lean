/-
Parametrised links with their components renumbered and turned.
-/
import Canon.Bridge.Proofs.Skein.Marked.Reparam

/-!
# Renumbered and turned parametrisations

A good parametrised link with its components renumbered and turned parametrises the same link,
and its axis, renumbered and run through in the same directions, is an axis of the new
parametrisation.

## Main results

* `Skein.MarkedBridge.isBandFamily_turn`: renumbered and turned annuli.
* `Skein.MarkedBridge.exists_turned`: renumbered and turned links.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- A turn of the rectangle is a change of its parameters. -/
theorem rectChange_rectTurn (r s : Bool) : RectChange (rectTurn r s) where
  contDiffOn := (contDiff_rectTurn r s).contDiffOn
  mapsTo _ hp := rectTurn_mem hp r s
  injOn := (rectTurn_injective r s).injOn
  surjOn := (image_rectTurn r s).ge
  immersion p hp := by
    rw [(hasFDerivAt_rectTurn r s p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_rect p hp)]
    exact rectTurnLin_injective r s
  end_iff _ _ := rectTurn_fst_end r s

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {n m n₂ m₂ : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

theorem rectTurnLin_apply (r s : Bool) (p : ℝ × ℝ) :
    rectTurnLin r s p = (turnSign r * p.1, turnSign s * p.2) := rfl

theorem abs_turnSign_mul (b : Bool) (x : ℝ) : |turnSign b * x| = |x| := by
  cases b <;> simp [turnSign]

theorem turnSign_mul_self (b : Bool) (x : ℝ) : turnSign b * (turnSign b * x) = x := by
  cases b <;> simp [turnSign]

/-- The differential of a turned annulus. -/
theorem mfderiv_loop_turn {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (r s : Bool) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (g ∘ rectTurnLin r s) p v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g (rectTurnLin r s p) (rectTurnLin r s v) := by
  rw [mfderiv_comp p (hg.mdifferentiableAt (by simp))
    (rectTurnLin r s).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

/-- The velocities of a turned annulus on its core. -/
theorem loopVel_loopAcross_turn {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (r s : Bool) (t : ℝ) :
    loopVel (g ∘ rectTurnLin r s) (t, 0) = turnSign r • loopVel g (turnSign r * t, 0) ∧
      loopAcross (g ∘ rectTurnLin r s) (t, 0) = turnSign s • loopAcross g (turnSign r * t, 0) := by
  constructor <;>
    exact (mfderiv_loop_turn hg r s _ _).trans
      ((loop_apply g _ _).trans (by simp [rectTurnLin_apply]; rfl))

/-- **Renumbered and turned annuli** are annuli with the same points. -/
theorem isBandFamily_turn (hc : IsBandFamily thickeningModel c) (e : Fin n₂ ≃ Fin n)
    (r s : Fin n₂ → Bool) :
    IsBandFamily thickeningModel (fun i => c (e i) ∘ rectTurnLin (r i) (s i)) ∧
      bandSet (fun i => c (e i) ∘ rectTurnLin (r i) (s i)) = bandSet c := by
  obtain ⟨hs, hper, himm, hinj, hint⟩ := hc
  refine ⟨⟨fun i => (hs _).comp (rectTurnLin (r i) (s i)).contDiff.contMDiff, fun i u x => ?_,
    fun i u x hx => ?_, fun i j u x u' x' hx hx' h => ?_, fun i u x hx => ?_⟩, ?_⟩
  · simp only [comp_apply, rectTurnLin_apply]
    cases r i
    · simp [turnSign, hper]
    · have := hper (e i) (turnSign true * (u + 1)) (turnSign (s i) * x)
      rw [← this]
      simp [turnSign]
  · intro v w h
    exact rectTurnLin_injective _ _ <| himm (e i) _ _ ((abs_turnSign_mul _ _).trans_le ‹_›) <|
      (mfderiv_loop_turn (hs _) _ _ _ v).symm.trans
        (Eq.trans h (mfderiv_loop_turn (hs _) _ _ _ w))
  · simp only [comp_apply, rectTurnLin_apply] at h
    obtain ⟨hij, hx0, k, hk⟩ := hinj _ _ _ _ _ _ ((abs_turnSign_mul _ _).trans_le ‹_›)
      ((abs_turnSign_mul _ _).trans_le ‹_›) h
    obtain rfl := e.injective hij
    refine ⟨rfl, mul_left_cancel₀ (turnSign_ne_zero _) hx0, ?_⟩
    cases hr : r i <;> rw [hr] at hk <;> simp only [turnSign, cond_false, cond_true] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · exact hint (e i) _ _ ((abs_turnSign_mul _ _).trans_le ‹_›)
  · ext y
    constructor
    · rintro ⟨i, u, x, hx, rfl⟩
      exact ⟨e i, _, _, (abs_turnSign_mul _ _).trans_le hx, rfl⟩
    · rintro ⟨i, u, x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      refine ⟨i, turnSign (r i) * u, turnSign (s i) * x, (abs_turnSign_mul _ _).trans_le hx, ?_⟩
      simp [rectTurnLin_apply, turnSign_mul_self]

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The line of levels of a turned rectangle of a parametrised link. -/
theorem coreLevel_turn (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (j : Fin m) (r s : Bool)
    (hu : ∀ b, ∃! p, p ∈ bandRect ∧ p.1 = endTime b ∧ ((a j ∘ rectTurn r s) p).1 ∈ B) (t : ℝ) :
    coreLevel B (a j ∘ rectTurn r s) t = turnSign s * coreLevel B (a j) (revTime r t) := by
  have key : ∀ b, endLevel B (a j ∘ rectTurn r s) (endTime b) =
      turnSign s * endLevel B (a j) (endTime (r ^^ b)) := fun b => by
    obtain ⟨hm, hB⟩ := endLevel_spec (uniqueEnd_of_param h j (r ^^ b))
    refine (eq_endLevel (endTime_mem b) (hu b) (turnSign_mul_mem hm s) ?_).symm
    rwa [comp_apply, rectTurn_level, revTime_endTime]
  have h0 := key false
  have h1 := key true
  simp only [endTime, cond_false, cond_true, Bool.xor_false, Bool.xor_true] at h0 h1
  simp only [coreLevel, levelLine, h0, h1]
  cases r <;> simp [revTime] <;> ring

/-- **A good parametrised link with renumbered and turned components**, and its axis. -/
theorem exists_turned {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc) (e : Fin m₂ ≃ Fin m)
    (r s : Fin m₂ → Bool) (e' : Fin n₂ ≃ Fin n) (r' s' : Fin n₂ → Bool)
    {loop₂ : Fin n₂ → ℝ → FramedPoint F} {arc₂ : Fin m₂ → ℝ → FramedPoint F}
    (hT₂ : IsMarkedCurves B loop₂ arc₂)
    (hl : ∀ i t, loop₂ i t = loop (e' i) (turnSign (r' i) * t))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arc₂ j t = arc (e j) (revTime (r j) t)) :
    IsGoodParam B (fun i => c (e' i) ∘ rectTurnLin (r' i) (s' i))
        (fun j => a (e j) ∘ rectTurn (r j) (s j)) ∧
      bandSystemSet (fun i => c (e' i) ∘ rectTurnLin (r' i) (s' i))
        (fun j => a (e j) ∘ rectTurn (r j) (s j)) = bandSystemSet c a ∧
      IsAxis B (fun i => c (e' i) ∘ rectTurnLin (r' i) (s' i))
        (fun j => a (e j) ∘ rectTurn (r j) (s j)) loop₂ arc₂ := by
  obtain ⟨hp, hgood⟩ := h
  obtain ⟨-, hl0, hlw, ha0, haw⟩ := hT
  obtain ⟨hc', hset⟩ := isBandFamily_turn hp.1.1 e' r' s'
  obtain ⟨hp₂, hset₂⟩ := isMarkedLinkParam_comp_rectChange hp hc' hset e
    (Λ := fun j => rectTurn (r j) (s j)) fun j => rectChange_rectTurn _ _
  refine ⟨⟨hp₂, fun j => isGood_turn (isRectBand_of_param hp (e j)) (hgood _) _ _⟩, hset₂,
    hT₂, fun i t => ?_, fun i t => ?_, fun j t ht => ?_, fun j => ?_⟩
  · rw [hl i t, hl0]
    simp [rectTurnLin_apply]
  · obtain ⟨h1, h2⟩ := loopVel_loopAcross_turn (hp.1.1.1 (e' i)) (r' i) (s' i) t
    rw [h1, h2, hl i t]
    refine Fintype.linearIndependent_iff.2 fun x hx => ?_
    have := Fintype.linearIndependent_iff.1 (hlw (e' i) (turnSign (r' i) * t))
      ![x 0 * turnSign (r' i), x 1 * turnSign (s' i), x 2] (by
        rw [← hx]
        simp [Fin.sum_univ_three, smul_smul])
    intro k
    fin_cases k
    · exact (mul_eq_zero.1 (this 0)).resolve_right (turnSign_ne_zero _)
    · exact (mul_eq_zero.1 (this 1)).resolve_right (turnSign_ne_zero _)
    · exact this 2
  · show _ = a (e j) (rectTurn (r j) (s j) (t, coreLevel B (a (e j) ∘ rectTurn (r j) (s j)) t))
    rw [coreLevel_turn hp (e j) _ _ (uniqueEnd_of_param hp₂ j), rectTurn_level,
      ha j t ht]
    exact ha0 _ _ (revTime_mem _ ht)
  · have hu := uniqueEnd_of_param hp₂ j
    have hn := isNormal_turn (isRectBand_of_param hp (e j)).smooth
      (fun t ht => coreLevel_mem hp (e j) ht) (haw (e j)) (r j) (s j)
    rw [show coreLevel B (a (e j) ∘ rectTurn (r j) (s j)) =
      fun t => turnSign (s j) * coreLevel B (a (e j)) (revTime (r j) t) from
      funext (coreLevel_turn hp (e j) _ _ hu)]
    refine ⟨hn.1.congr fun t ht => ?_, fun t ht => ?_, hT₂.vertical j⟩
    · exact framedPoint_ext rfl (congrArg FramedPoint.vector (ha j t ht) :)
    · show LinearIndependent ℝ ![_, _, (arc₂ j t).vector]
      rw [ha j t ht]
      exact hn.2.1 t ht

end Skein.MarkedBridge
